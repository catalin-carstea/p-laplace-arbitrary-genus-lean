import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory Set
open scoped ENNReal

namespace PLaplaceGenus

/-- The normal difference quotient is bounded by the average of the
absolute derivative along the segment starting at the boundary. -/
theorem ofReal_normalDifference_le_average {u : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (|u t - u 0| / t) ≤
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv u (t * s)| := by
  have hd : Continuous (deriv u) := hu.continuous_deriv_one
  have hFTC : (∫ x in (0 : ℝ)..t, deriv u x) = u t - u 0 :=
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (hu.differentiable one_ne_zero) x) (hd.intervalIntegrable _ _)
  have hscale : (∫ s in (0 : ℝ)..1, deriv u (t * s)) = t⁻¹ * (u t - u 0) := by
    simpa only [mul_zero, mul_one, smul_eq_mul, hFTC] using
      intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (deriv u) ht.ne'
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (f := fun s : ℝ => deriv u (t * s)) (μ := volume) zero_le_one
  rw [hscale, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ht)] at hnorm
  simp only [Real.norm_eq_abs] at hnorm
  rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc] at hnorm
  calc
    _ ≤ ENNReal.ofReal (∫ s in Ioo (0 : ℝ) 1, |deriv u (t * s)|) := by
      rw [div_eq_mul_inv, mul_comm |u t - u 0|]
      exact ENNReal.ofReal_le_ofReal hnorm
    _ = _ := ofReal_integral_eq_lintegral_ofReal
      (((hd.comp (continuous_const.mul continuous_id)).abs.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)

/-- Positive dilation of a nonnegative integral on the half-line. -/
theorem lintegral_dilation_Ioi(s : ℝ) (hs : 0 < s) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ t in Ioi 0, F (s*t)) = ENNReal.ofReal s⁻¹ * ∫⁻ t in Ioi 0, F t := by
  have hp : (fun t : ℝ => s * t) ⁻¹' Ioi 0 = Ioi 0 := by
    ext t
    simp only [mem_preimage, mem_Ioi, mul_pos_iff_of_pos_left hs]
  have h := setLIntegral_map (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi hF (measurable_const_mul s)
  rw [hp, Real.map_volume_mul_left (ne_of_gt hs), Measure.restrict_smul, lintegral_smul_measure] at h
  simpa [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] using h.symm

/-- The integrable dilation factor in the Hardy averaging estimate. -/
theorem lintegral_hardy_factor {p : ℝ} (hp : 1 < p) :
    (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ (-(1 / p)))) = ENNReal.ofReal (p / (p - 1)) := by
  have hpos : 0 < p := zero_lt_one.trans hp
  have hlt : 1 / p < 1 := (div_lt_one hpos).2 hp
  have hexp : -1 < -(1 / p) := by linarith
  have hint := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hexp
  have hposAE : ∀ᵐ s : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ s ^ (-(1 / p)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact Real.rpow_nonneg (le_of_lt hs.1) _
  have hInt : (∫ s in (0 : ℝ)..1, s ^ (-(1 / p))) = p / (p - 1) := by
    rw [integral_rpow (.inl hexp), Real.one_rpow, Real.zero_rpow (by linarith : -(1 / p) + 1 ≠ 0),
      sub_zero]
    have heq : -(1 / p) + 1 = (p - 1) / p := by
      field_simp [hpos.ne']
      ring
    rw [heq, div_div_eq_mul_div, one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal _ hposAE, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, hInt]
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact hint.1

end PLaplaceGenus
