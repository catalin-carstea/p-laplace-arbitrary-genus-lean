import CauchyOperatorIntegralPlanar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Curve restriction of the omitted Cauchy kernel (Lemma 3, part 2, curve assertion, planar)

In a straightening chart the curve is the segment `Γ = [-A, A] ⊂ ℝ ⊂ ℂ`. For the omitted kernel
`k_ε(z, w) = |z - w|⁻¹ 1_{|z - w| < ε}`:

* `segmentOmit_le_log` : `∫_Γ k_ε(t, w) dt ≤ 2 (1 + log (ε / d))` for `0 < d = |Im w| ≤ ε`;
* `segmentOmit_eq_zero_of_le_abs_im`, `segmentOmit_eq_zero_of_le_abs_re` : it vanishes for
  `|Im w| ≥ ε` or `|Re w| ≥ A + ε`;
* `lintegral_segmentOmit_rpow_le` : `∫ (∫_Γ k_ε)^3 dA ≤ 21952 (A + ε) ε`, i.e. the `L³` area norm
  is `≤ c ε^{1/3}`;
* `lintegral_segment_omit_mul_le` : **Hölder**: `∫_Γ ∫ k_ε(t, w) |f(w)| dA dt ≤ (21952 (A+ε) ε)^{1/3} ‖f‖_{3/2}`,
  so the omitted part of the restriction operator `L^{3/2} → L¹(Γ)` has norm `≤ c ε^{1/3}`.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped ENNReal Topology

noncomputable section

namespace PLaplaceGenus

/-- The omitted kernel `|z - w|⁻¹ 1_{|z - w| < ε}`, with values in `ℝ≥0∞`. -/
def omitKernel (ε : ℝ) (z w : ℂ) : ℝ≥0∞ :=
  if dist z w < ε then ENNReal.ofReal (dist z w)⁻¹ else 0

/-- The integral of the omitted kernel along the segment `[-A, A] ⊂ ℝ ⊂ ℂ`. -/
def segmentOmit (ε A : ℝ) (w : ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (-A) A, omitKernel ε (t : ℂ) w

theorem measurable_omitKernel (ε : ℝ) :
    Measurable fun p : ℂ × ℂ => omitKernel ε p.1 p.2 := by
  unfold omitKernel
  refine Measurable.ite (measurableSet_lt measurable_dist measurable_const) ?_ measurable_const
  exact ENNReal.measurable_ofReal.comp (measurable_dist.inv)

/-- Symmetrization: `∫ f(|s|) ds ≤ 2 ∫_{s ≥ 0} f(s) ds`. -/
theorem lintegral_comp_abs_le {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f |s| ≤ 2 * ∫⁻ s in Ici 0, f s := by
  set g : ℝ → ℝ≥0∞ := (Ici 0).indicator f
  have hg : Measurable g := hf.indicator measurableSet_Ici
  have hpt : ∀ s, f |s| ≤ g s + g (-s) := by
    intro s
    by_cases hs : 0 ≤ s
    · rw [abs_of_nonneg hs]
      exact le_add_right (le_of_eq (indicator_of_mem (mem_Ici.2 hs) f).symm)
    · rw [abs_of_neg (not_le.1 hs)]
      exact le_add_left (le_of_eq (indicator_of_mem (mem_Ici.2 (by linarith)) f).symm)
  calc ∫⁻ s, f |s| ≤ ∫⁻ s, (g s + g (-s)) := lintegral_mono hpt
    _ = (∫⁻ s, g s) + ∫⁻ s, g (-s) := lintegral_add_left hg (fun s => g (-s))
    _ = 2 * ∫⁻ s in Ici 0, f s := by
        rw [lintegral_neg_eq_self (fun s => g s), lintegral_indicator measurableSet_Ici]
        ring

/-- `∫_0^ε (max(y, s))⁻¹ ds ≤ 1 + log (ε / y)` for `0 < y ≤ ε`. -/
theorem lintegral_inv_max_le {y ε : ℝ} (hy : 0 < y) (hyε : y ≤ ε) :
    ∫⁻ s in Ici 0, (Iio ε).indicator (fun s => ENNReal.ofReal (max y s)⁻¹) s ≤
      ENNReal.ofReal (1 + Real.log (ε / y)) := by
  have hpt : ∀ s ∈ Ici (0 : ℝ), (Iio ε).indicator (fun s => ENNReal.ofReal (max y s)⁻¹) s ≤
      (Icc 0 y).indicator (fun _ => ENNReal.ofReal y⁻¹) s +
        (Ioc y ε).indicator (fun s => ENNReal.ofReal s⁻¹) s := by
    intro s hs
    by_cases hsε : s < ε
    · rw [indicator_of_mem (mem_Iio.2 hsε)]
      by_cases hsy : s ≤ y
      · rw [max_eq_left hsy, indicator_of_mem (mem_Icc.2 ⟨hs, hsy⟩)]
        exact le_self_add
      · rw [max_eq_right (not_le.1 hsy).le, indicator_of_mem (mem_Ioc.2 ⟨not_le.1 hsy, hsε.le⟩)]
        exact le_add_self
    · rw [indicator_of_notMem (fun h => hsε (mem_Iio.1 h))]
      exact bot_le
  have hlog : 0 ≤ Real.log (ε / y) :=
    Real.log_nonneg ((one_le_div hy).2 hyε)
  have hint : ∫⁻ s in Ioc y ε, ENNReal.ofReal s⁻¹ = ENNReal.ofReal (Real.log (ε / y)) := by
    have hi : IntegrableOn (fun s : ℝ => s⁻¹) (Ioc y ε) :=
      ((continuousOn_inv₀.mono fun s (hs : s ∈ Icc y ε) => (hy.trans_le hs.1).ne').integrableOn_Icc
        (μ := volume)).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs =>
        inv_nonneg.2 (hy.trans hs.1).le)),
      ← intervalIntegral.integral_of_le hyε, integral_inv_of_pos hy (hy.trans_le hyε)]
  calc ∫⁻ s in Ici 0, (Iio ε).indicator (fun s => ENNReal.ofReal (max y s)⁻¹) s
      ≤ ∫⁻ s in Ici 0, ((Icc 0 y).indicator (fun _ => ENNReal.ofReal y⁻¹) s +
          (Ioc y ε).indicator (fun s => ENNReal.ofReal s⁻¹) s) :=
        setLIntegral_mono' measurableSet_Ici hpt
    _ ≤ ∫⁻ s, ((Icc 0 y).indicator (fun _ => ENNReal.ofReal y⁻¹) s +
          (Ioc y ε).indicator (fun s => ENNReal.ofReal s⁻¹) s) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal y⁻¹ * volume (Icc 0 y) + ENNReal.ofReal (Real.log (ε / y)) := by
        rw [lintegral_add_left ((measurable_const.indicator measurableSet_Icc)),
          lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Ioc,
          setLIntegral_const, hint, mul_comm]
    _ = ENNReal.ofReal (1 + Real.log (ε / y)) := by
        rw [Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.2 hy.le),
          inv_mul_cancel₀ hy.ne', ENNReal.ofReal_add zero_le_one hlog]

theorem dist_ofReal_ge_abs_im (t : ℝ) (w : ℂ) : |w.im| ≤ dist (t : ℂ) w := by
  rw [dist_eq_norm]
  refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm ((t : ℂ) - w))
  simp

theorem dist_ofReal_ge_abs_re (t : ℝ) (w : ℂ) : |t - w.re| ≤ dist (t : ℂ) w := by
  rw [dist_eq_norm]
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm ((t : ℂ) - w))
  simp

/-- **The logarithmic bound** for the omitted kernel along the segment. -/
theorem segmentOmit_le_log (A : ℝ) {ε : ℝ} {w : ℂ} (hy : 0 < |w.im|) (hyε : |w.im| ≤ ε) :
    segmentOmit ε A w ≤ ENNReal.ofReal (2 * (1 + Real.log (ε / |w.im|))) := by
  set y := |w.im|
  set H : ℝ → ℝ≥0∞ := (Iio ε).indicator fun s => ENNReal.ofReal (max y s)⁻¹ with hH
  have hHm : Measurable H :=
    (ENNReal.measurable_ofReal.comp (measurable_const.max measurable_id).inv).indicator
      measurableSet_Iio
  have hpt : ∀ t : ℝ, omitKernel ε t w ≤ H |t - w.re| := by
    intro t
    unfold omitKernel
    split_ifs with hd
    · have h1 := dist_ofReal_ge_abs_im t w
      have h2 := dist_ofReal_ge_abs_re t w
      rw [hH, indicator_of_mem (mem_Iio.2 (h2.trans_lt hd))]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ (lt_max_of_lt_left hy) (max_le h1 h2))
    · exact bot_le
  calc segmentOmit ε A w ≤ ∫⁻ t : ℝ, omitKernel ε t w := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ t : ℝ, H |t - w.re| := lintegral_mono hpt
    _ = ∫⁻ s, H |s| := lintegral_sub_right_eq_self (fun s => H |s|) w.re
    _ ≤ 2 * ∫⁻ s in Ici 0, H s := lintegral_comp_abs_le hHm
    _ ≤ 2 * ENNReal.ofReal (1 + Real.log (ε / y)) := by
        gcongr
        exact lintegral_inv_max_le hy hyε
    _ = ENNReal.ofReal (2 * (1 + Real.log (ε / y))) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

theorem segmentOmit_eq_zero_of_le_abs_im (A : ℝ) {ε : ℝ} {w : ℂ} (h : ε ≤ |w.im|) :
    segmentOmit ε A w = 0 := by
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun t => ?_)
  simp only [omitKernel, Pi.zero_apply]
  exact ite_eq_right_iff.2 fun hd => absurd hd (not_lt.2 (h.trans (dist_ofReal_ge_abs_im t w)))

theorem segmentOmit_eq_zero_of_le_abs_re {A ε : ℝ} {w : ℂ} (h : A + ε ≤ |w.re|) :
    segmentOmit ε A w = 0 := by
  rw [segmentOmit, setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 0)
    (fun t ht => ?_), lintegral_zero]
  simp only [omitKernel]
  refine ite_eq_right_iff.2 fun hd => absurd hd ?_
  intro hd
  have h2 := dist_ofReal_ge_abs_re t w
  have : |w.re| ≤ |t| + |t - w.re| := by
    have := abs_sub_abs_le_abs_sub w.re t
    rw [abs_sub_comm] at this
    linarith
  have ht' : |t| ≤ A := abs_le.2 ⟨ht.1, ht.2⟩
  linarith

theorem measurable_segmentOmit (ε A : ℝ) : Measurable (segmentOmit ε A) :=
  ((measurable_omitKernel ε).comp ((Complex.measurable_ofReal.comp measurable_fst).prodMk
    measurable_snd)).lintegral_prod_left'

/-- The real inequality behind the `L³` bound: `(2 (1 + log (ε / y)))³ ≤ 2744 ε^{1/2} y^{-1/2}`. -/
theorem log_bound_cube {y ε : ℝ} (hy : 0 < y) (hyε : y ≤ ε) :
    (2 * (1 + Real.log (ε / y))) ^ (3 : ℝ) ≤ 2744 * ε ^ (1 / 2 : ℝ) * y ^ (-(1 / 2) : ℝ) := by
  have hx : 1 ≤ ε / y := (one_le_div hy).2 hyε
  have hx0 : 0 ≤ ε / y := zero_le_one.trans hx
  set u := (ε / y) ^ (1 / 6 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hx (by norm_num)
  have hlog : Real.log (ε / y) ≤ 6 * u := by
    have h := Real.log_le_rpow_div hx0 (show (0 : ℝ) < 1 / 6 by norm_num)
    rw [hu]
    linarith [show (ε / y) ^ (1 / 6 : ℝ) / (1 / 6) = 6 * (ε / y) ^ (1 / 6 : ℝ) by ring]
  have hlog0 : 0 ≤ Real.log (ε / y) := Real.log_nonneg hx
  have h1 : 2 * (1 + Real.log (ε / y)) ≤ 14 * u := by linarith
  have h3 : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ 3 := fun x => by
    rw [← Real.rpow_natCast]; norm_num
  calc (2 * (1 + Real.log (ε / y))) ^ (3 : ℝ) ≤ (14 * u) ^ (3 : ℝ) :=
        Real.rpow_le_rpow (by linarith) h1 (by norm_num)
    _ = 2744 * u ^ (3 : ℝ) := by rw [h3, h3]; ring
    _ = 2744 * (ε / y) ^ (1 / 2 : ℝ) := by
        rw [hu, ← Real.rpow_mul hx0]; norm_num
    _ = 2744 * ε ^ (1 / 2 : ℝ) * y ^ (-(1 / 2) : ℝ) := by
        rw [Real.div_rpow (hy.le.trans hyε) hy.le, Real.rpow_neg hy.le, div_eq_mul_inv, mul_assoc]

/-- `∫_{-ε}^{ε} |y|^{-1/2} dy ≤ 4 ε^{1/2}`. -/
theorem lintegral_abs_rpow_le {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ y, (Iio ε).indicator (fun u => ENNReal.ofReal u ^ (-(1 / 2) : ℝ)) |y| ≤
      2 * ENNReal.ofReal (2 * ε ^ (1 / 2 : ℝ)) := by
  have hm : Measurable ((Iio ε).indicator fun u : ℝ => ENNReal.ofReal u ^ (-(1 / 2) : ℝ)) :=
    (ENNReal.measurable_ofReal.pow_const _).indicator measurableSet_Iio
  refine (lintegral_comp_abs_le hm).trans ?_
  gcongr
  have hset : Iio ε ∩ Ici (0 : ℝ) = Ico 0 ε := by
    ext x
    simp [and_comm]
  rw [setLIntegral_indicator measurableSet_Iio, hset, setLIntegral_congr Ioo_ae_eq_Ico.symm,
    setLIntegral_congr_fun measurableSet_Ioo (g := fun a => ENNReal.ofReal (a ^ (-(1 / 2) : ℝ)))
      (fun a ha => ENNReal.ofReal_rpow_of_pos ha.1)]
  have hii : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 ε :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hi : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) (Ioo 0 ε) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).1 hii).mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun a ha => Real.rpow_nonneg ha.1.le _)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε.le,
    integral_rpow (Or.inl (by norm_num))]
  apply le_of_eq
  congr 1
  rw [Real.zero_rpow (by norm_num)]
  norm_num
  ring

/-- **The `L³` bound**: `∫ (∫_Γ k_ε)^3 dA ≤ 21952 (A + ε) ε`, i.e. `‖∫_Γ k_ε‖_{L³} ≤ c ε^{1/3}`. -/
theorem lintegral_segmentOmit_rpow_le {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) :
    ∫⁻ w, segmentOmit ε A w ^ (3 : ℝ) ≤ ENNReal.ofReal (21952 * (A + ε) * ε) := by
  set c : ℝ≥0∞ := ENNReal.ofReal (2744 * ε ^ (1 / 2 : ℝ)) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  set G : ℝ → ℝ≥0∞ := (Iio ε).indicator (fun u => ENNReal.ofReal u ^ (-(1 / 2) : ℝ)) with hG
  have hGm : Measurable G :=
    (ENNReal.measurable_ofReal.pow_const _).indicator measurableSet_Iio
  set gx : ℝ → ℝ≥0∞ := (Ioo (-(A + ε)) (A + ε)).indicator 1 with hgxd
  have hgxm : Measurable gx := measurable_const.indicator measurableSet_Ioo
  set gy : ℝ → ℝ≥0∞ := fun y => c * G |y| with hgyd
  have hgym : Measurable gy := measurable_const.mul (hGm.comp continuous_abs.measurable)
  have hpt : ∀ w : ℂ, segmentOmit ε A w ^ (3 : ℝ) ≤ gx w.re * gy w.im := by
    intro w
    by_cases him : ε ≤ |w.im|
    · rw [segmentOmit_eq_zero_of_le_abs_im A him, ENNReal.zero_rpow_of_pos (by norm_num)]
      exact bot_le
    by_cases hre : A + ε ≤ |w.re|
    · rw [segmentOmit_eq_zero_of_le_abs_re hre, ENNReal.zero_rpow_of_pos (by norm_num)]
      exact bot_le
    rw [not_le] at him hre
    have hgx : gx w.re = 1 := by
      rw [hgxd, indicator_of_mem (mem_Ioo.2 (abs_lt.1 hre))]
      rfl
    rw [hgx, one_mul, hgyd]
    simp only [hG, indicator_of_mem (mem_Iio.2 him)]
    by_cases h0 : w.im = 0
    · rw [h0, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num),
        ENNReal.mul_top hc0]
      exact le_top
    · have hy : 0 < |w.im| := abs_pos.2 h0
      have hlog : 0 ≤ Real.log (ε / |w.im|) := Real.log_nonneg ((one_le_div hy).2 him.le)
      calc segmentOmit ε A w ^ (3 : ℝ)
          ≤ ENNReal.ofReal (2 * (1 + Real.log (ε / |w.im|))) ^ (3 : ℝ) :=
            ENNReal.rpow_le_rpow (segmentOmit_le_log A hy him.le) (by norm_num)
        _ = ENNReal.ofReal ((2 * (1 + Real.log (ε / |w.im|))) ^ (3 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
        _ ≤ ENNReal.ofReal (2744 * ε ^ (1 / 2 : ℝ) * |w.im| ^ (-(1 / 2) : ℝ)) :=
            ENNReal.ofReal_le_ofReal (log_bound_cube hy him.le)
        _ = c * ENNReal.ofReal |w.im| ^ (-(1 / 2) : ℝ) := by
            rw [hc, ENNReal.ofReal_rpow_of_pos hy, ← ENNReal.ofReal_mul (by positivity)]
  have hprod : ∫⁻ w : ℂ, gx w.re * gy w.im = ∫⁻ p : ℝ × ℝ, gx p.1 * gy p.2 := by
    have h := Complex.volume_preserving_equiv_real_prod.lintegral_comp
      (f := fun p : ℝ × ℝ => gx p.1 * gy p.2) ((hgxm.comp measurable_fst).mul
        (hgym.comp measurable_snd))
    simpa using h
  have hε2 : ε ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ) = ε := by
    rw [← Real.rpow_add hε]
    norm_num
  calc ∫⁻ w, segmentOmit ε A w ^ (3 : ℝ) ≤ ∫⁻ w : ℂ, gx w.re * gy w.im := lintegral_mono hpt
    _ = (∫⁻ x, gx x) * ∫⁻ y, gy y := by
        rw [hprod, Measure.volume_eq_prod]
        exact lintegral_prod_mul hgxm.aemeasurable hgym.aemeasurable
    _ ≤ ENNReal.ofReal (2 * (A + ε)) * (c * (2 * ENNReal.ofReal (2 * ε ^ (1 / 2 : ℝ)))) := by
        gcongr
        · rw [hgxd, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
          exact le_of_eq (congrArg ENNReal.ofReal (by ring))
        · rw [hgyd, lintegral_const_mul c (f := fun y => G |y|) (hGm.comp continuous_abs.measurable)]
          gcongr
          exact lintegral_abs_rpow_le hε
    _ = ENNReal.ofReal (21952 * (A + ε) * ε) := by
        rw [hc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        linear_combination (21952 * (A + ε)) * hε2

/-- **Hölder for the curve restriction**: the omitted part of the restriction operator
`L^{3/2} → L¹(Γ)` has norm at most `(21952 (A + ε) ε)^{1/3}`:
`∫_Γ ∫ k_ε(t, w) |f(w)| dA(w) dt ≤ (21952 (A + ε) ε)^{1/3} ‖f‖_{3/2}`. -/
theorem lintegral_segment_omit_mul_le {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ t in Icc (-A) A, ∫⁻ w, omitKernel ε t w * ‖f w‖ₑ ≤
      ENNReal.ofReal ((21952 * (A + ε) * ε) ^ (1 / 3 : ℝ)) * eLpNorm f (3 / 2) volume := by
  have hk : Measurable fun p : ℝ × ℂ => omitKernel ε (p.1 : ℂ) p.2 :=
    (measurable_omitKernel ε).comp (f := fun p : ℝ × ℂ => ((p.1 : ℂ), p.2)) (by fun_prop)
  have hfe : AEMeasurable (fun w => ‖f w‖ₑ) volume := hf.eNorm
  have hm : AEMeasurable (uncurry fun (t : ℝ) (w : ℂ) => omitKernel ε t w * ‖f w‖ₑ)
      ((volume.restrict (Icc (-A) A)).prod volume) :=
    hk.aemeasurable.mul (hfe.comp_snd (μ := volume.restrict (Icc (-A) A)))
  rw [lintegral_lintegral_swap hm]
  have h1 : ∀ w, ∫⁻ t in Icc (-A) A, omitKernel ε t w * ‖f w‖ₑ =
      segmentOmit ε A w * ‖f w‖ₑ := by
    intro w
    have hkw : Measurable fun t : ℝ => omitKernel ε (t : ℂ) w :=
      (measurable_omitKernel ε).comp (f := fun t : ℝ => ((t : ℂ), w)) (by fun_prop)
    rw [segmentOmit]
    exact lintegral_mul_const _ hkw
  simp_rw [h1]
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h3 : (∫⁻ w, segmentOmit ε A w ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤
      ENNReal.ofReal ((21952 * (A + ε) * ε) ^ (1 / 3 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    exact ENNReal.rpow_le_rpow (lintegral_segmentOmit_rpow_le hε hA) (by norm_num)
  have ht : ((3 : ℝ≥0∞) / 2).toReal = 3 / 2 := by
    rw [ENNReal.toReal_div]
    norm_num
  have hL : (∫⁻ w, ‖f w‖ₑ ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) = eLpNorm f (3 / 2) volume := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (ENNReal.div_ne_top (by simp) (by simp)) hf, eLpNorm', ht]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
    (measurable_segmentOmit ε A).aemeasurable hfe
  rw [hL] at hH
  exact hH.trans (mul_le_mul_left h3 _)

/-! ### General chord-arc curves -/

/-- `∫_0^∞ 1_{κu < 2ε} / max(d, κu - d) du ≤ (2/κ)(1 + log (ε/d))` for `0 < d ≤ ε`. -/
theorem lintegral_chordArc_profile_le {κ d ε : ℝ} (hκ : 0 < κ) (hd : 0 < d) (hdε : d ≤ ε) :
    ∫⁻ u in Ici 0, (Iio (2 * ε / κ)).indicator
        (fun u => ENNReal.ofReal (max d (κ * u - d))⁻¹) u ≤
      ENNReal.ofReal (2 / κ * (1 + Real.log (ε / d))) := by
  set p := 2 * d / κ with hp
  set q := 2 * ε / κ with hq
  have hp0 : 0 < p := by positivity
  have hpq : p ≤ q := by rw [hp, hq]; gcongr
  have hpt : ∀ u ∈ Ici (0 : ℝ), (Iio q).indicator
      (fun u => ENNReal.ofReal (max d (κ * u - d))⁻¹) u ≤
      (Icc 0 p).indicator (fun _ => ENNReal.ofReal d⁻¹) u +
        (Ioc p q).indicator (fun u => ENNReal.ofReal (2 / κ * u⁻¹)) u := by
    intro u hu
    by_cases huq : u < q
    · rw [indicator_of_mem (mem_Iio.2 huq)]
      by_cases hup : u ≤ p
      · rw [indicator_of_mem (mem_Icc.2 ⟨hu, hup⟩)]
        exact le_add_right (ENNReal.ofReal_le_ofReal (inv_anti₀ hd (le_max_left _ _)))
      · have hup' : p < u := not_le.1 hup
        rw [indicator_of_mem (mem_Ioc.2 ⟨hup', huq.le⟩)]
        refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
        have hu0 : 0 < u := hp0.trans hup'
        have h2 : κ * u / 2 ≤ κ * u - d := by
          have : 2 * d < κ * u := by
            rw [hp, div_lt_iff₀ hκ] at hup'
            linarith
          linarith
        have h3 : 0 < κ * u / 2 := by positivity
        calc (max d (κ * u - d))⁻¹ ≤ (κ * u / 2)⁻¹ :=
              inv_anti₀ h3 (h2.trans (le_max_right _ _))
          _ = 2 / κ * u⁻¹ := by field_simp
    · rw [indicator_of_notMem (fun h => huq (mem_Iio.1 h))]
      exact bot_le
  have hlog : 0 ≤ Real.log (ε / d) := Real.log_nonneg ((one_le_div hd).2 hdε)
  have hint : ∫⁻ u in Ioc p q, ENNReal.ofReal (2 / κ * u⁻¹) =
      ENNReal.ofReal (2 / κ * Real.log (ε / d)) := by
    have hi : IntegrableOn (fun u : ℝ => 2 / κ * u⁻¹) (Ioc p q) :=
      (((continuousOn_inv₀.mono fun u (hu : u ∈ Icc p q) => (hp0.trans_le hu.1).ne').const_smul
        (2 / κ)).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u hu =>
        mul_nonneg (by positivity) (inv_nonneg.2 (hp0.trans hu.1).le))),
      ← intervalIntegral.integral_of_le hpq, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hp0 (hp0.trans_le hpq)]
    congr 3
    rw [hp, hq]
    field_simp
  calc ∫⁻ u in Ici 0, (Iio (2 * ε / κ)).indicator
        (fun u => ENNReal.ofReal (max d (κ * u - d))⁻¹) u
      ≤ ∫⁻ u in Ici 0, ((Icc 0 p).indicator (fun _ => ENNReal.ofReal d⁻¹) u +
          (Ioc p q).indicator (fun u => ENNReal.ofReal (2 / κ * u⁻¹)) u) :=
        setLIntegral_mono' measurableSet_Ici hpt
    _ ≤ ∫⁻ u, ((Icc 0 p).indicator (fun _ => ENNReal.ofReal d⁻¹) u +
          (Ioc p q).indicator (fun u => ENNReal.ofReal (2 / κ * u⁻¹)) u) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal d⁻¹ * volume (Icc 0 p) +
          ENNReal.ofReal (2 / κ * Real.log (ε / d)) := by
        rw [lintegral_add_left ((measurable_const.indicator measurableSet_Icc)),
          lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Ioc,
          setLIntegral_const, hint, mul_comm]
    _ = ENNReal.ofReal (2 / κ * (1 + Real.log (ε / d))) := by
        rw [Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.2 hd.le),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [hp]
        field_simp

/-- **The logarithmic bound along a chord-arc curve**: for `γ` on `[a, b]` with
`κ |s - t| ≤ |γ s - γ t|` and `|γ'| ≤ Λ`, and a point `w` at distance `d = |γ t₀ - w| > 0` from the
curve (`t₀` a nearest parameter), `∫_a^b |γ'(t)| |γ(t) - w|⁻¹ 1_{|γ(t) - w| < ε} dt ≤
(4Λ/κ)(1 + log (ε/d))` if `d ≤ ε`; the integral vanishes if `d ≥ ε`. -/
theorem lintegral_curve_omit_le {γ : ℝ → ℂ} {a b κ Λ ε : ℝ} (hκ : 0 < κ) (hΛ : 0 ≤ Λ)
    (hlow : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, κ * |s - t| ≤ ‖γ s - γ t‖)
    (hder : ∀ t ∈ Icc a b, ‖deriv γ t‖ ≤ Λ) {w : ℂ} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hmin : ∀ t ∈ Icc a b, ‖γ t₀ - w‖ ≤ ‖γ t - w‖) (hd : 0 < ‖γ t₀ - w‖)
    (hdε : ‖γ t₀ - w‖ ≤ ε) :
    ∫⁻ t in Icc a b, ENNReal.ofReal ‖deriv γ t‖ * omitKernel ε (γ t) w ≤
      ENNReal.ofReal (Λ * (4 / κ * (1 + Real.log (ε / ‖γ t₀ - w‖)))) := by
  set d := ‖γ t₀ - w‖
  set H : ℝ → ℝ≥0∞ := (Iio (2 * ε / κ)).indicator
    (fun u => ENNReal.ofReal (max d (κ * u - d))⁻¹) with hH
  have hHm : Measurable H :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.max ((measurable_const.mul measurable_id).sub measurable_const)).inv).indicator
      measurableSet_Iio
  have hpt : ∀ t ∈ Icc a b, ENNReal.ofReal ‖deriv γ t‖ * omitKernel ε (γ t) w ≤
      ENNReal.ofReal Λ * H |t - t₀| := by
    intro t ht
    gcongr
    · exact hder t ht
    unfold omitKernel
    split_ifs with hdist
    · rw [dist_eq_norm] at hdist
      have h1 : d ≤ ‖γ t - w‖ := hmin t ht
      have h2 : κ * |t - t₀| - d ≤ ‖γ t - w‖ := by
        have h3 := hlow t ht t₀ ht₀
        have h4 : ‖γ t - γ t₀‖ ≤ ‖γ t - w‖ + d := by
          calc ‖γ t - γ t₀‖ = ‖(γ t - w) - (γ t₀ - w)‖ := by ring_nf
            _ ≤ ‖γ t - w‖ + ‖γ t₀ - w‖ := norm_sub_le _ _
        linarith
      have h5 : |t - t₀| < 2 * ε / κ := by
        rw [lt_div_iff₀ hκ]
        linarith
      rw [hH, indicator_of_mem (mem_Iio.2 h5), dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ (lt_max_of_lt_left hd) (max_le h1 h2))
    · exact bot_le
  calc ∫⁻ t in Icc a b, ENNReal.ofReal ‖deriv γ t‖ * omitKernel ε (γ t) w
      ≤ ∫⁻ t in Icc a b, ENNReal.ofReal Λ * H |t - t₀| := setLIntegral_mono'
        measurableSet_Icc hpt
    _ ≤ ∫⁻ t, ENNReal.ofReal Λ * H |t - t₀| := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal Λ * ∫⁻ s, H |s| := by
        rw [lintegral_const_mul (ENNReal.ofReal Λ) (f := fun t => H |t - t₀|)
          (hHm.comp (continuous_abs.measurable.comp (measurable_id.sub measurable_const))),
          lintegral_sub_right_eq_self (fun s => H |s|) t₀]
    _ ≤ ENNReal.ofReal Λ * (2 * ENNReal.ofReal (2 / κ * (1 + Real.log (ε / d)))) := by
        gcongr
        exact (lintegral_comp_abs_le hHm).trans
          (by gcongr; exact lintegral_chordArc_profile_le hκ hd hdε)
    _ = ENNReal.ofReal (Λ * (4 / κ * (1 + Real.log (ε / d)))) := by
        have hlog : 0 ≤ Real.log (ε / d) := Real.log_nonneg ((one_le_div hd).2 hdε)
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul hΛ]
        congr 1
        ring

/-- The curve integral of the omitted kernel vanishes at distance `≥ ε`. -/
theorem lintegral_curve_omit_eq_zero {γ : ℝ → ℂ} {a b ε : ℝ} {w : ℂ} {t₀ : ℝ}
    (hmin : ∀ t ∈ Icc a b, ‖γ t₀ - w‖ ≤ ‖γ t - w‖) (hdε : ε ≤ ‖γ t₀ - w‖) :
    ∫⁻ t in Icc a b, ENNReal.ofReal ‖deriv γ t‖ * omitKernel ε (γ t) w = 0 := by
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 0) (fun t ht => ?_), lintegral_zero]
  simp only [omitKernel, dist_eq_norm]
  rw [ite_eq_right_iff.2 fun h => absurd h (not_lt.2 (hdε.trans (hmin t ht))), mul_zero]

end PLaplaceGenus

#print axioms PLaplaceGenus.segmentOmit_le_log
#print axioms PLaplaceGenus.segmentOmit_eq_zero_of_le_abs_im
#print axioms PLaplaceGenus.segmentOmit_eq_zero_of_le_abs_re
#print axioms PLaplaceGenus.lintegral_segmentOmit_rpow_le
#print axioms PLaplaceGenus.lintegral_segment_omit_mul_le
#print axioms PLaplaceGenus.lintegral_curve_omit_le
#print axioms PLaplaceGenus.lintegral_curve_omit_eq_zero
