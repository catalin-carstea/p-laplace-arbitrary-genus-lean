import CauchyKernelIntegralNormBounds

open MeasureTheory Set Metric ENNReal

namespace PLaplaceGenus

/-- Piecewise-linear cutoff: `1` on `(-∞, 1/2]`, `0` on `[1, ∞)`, linear in between. -/
noncomputable def cutoff (t : ℝ) : ℝ := max 0 (min 1 (2 - 2 * t))

theorem cutoff_continuous : Continuous cutoff := by
  unfold cutoff; fun_prop

theorem cutoff_nonneg (t : ℝ) : 0 ≤ cutoff t := le_max_left _ _

theorem cutoff_le_one (t : ℝ) : cutoff t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem cutoff_of_le {t : ℝ} (h : t ≤ 1 / 2) : cutoff t = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem cutoff_of_ge {t : ℝ} (h : 1 ≤ t) : cutoff t = 0 := by
  unfold cutoff
  rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]

/-- Truncated kernel `k_ε(z,w) = (1 - χ(‖z-w‖/ε)) (z-w)⁻¹`. -/
noncomputable def truncKernel (ε : ℝ) (z w : ℂ) : ℂ :=
  (1 - (cutoff (‖z - w‖ / ε) : ℂ)) * (z - w)⁻¹

/-- Singular part `χ(‖z-w‖/ε) (z-w)⁻¹`. -/
noncomputable def singKernel (ε : ℝ) (z w : ℂ) : ℂ :=
  (cutoff (‖z - w‖ / ε) : ℂ) * (z - w)⁻¹

/-- The truncated Cauchy operator. -/
noncomputable def truncOp (ε : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ := ∫ w, truncKernel ε z w * f w

theorem trunc_add_sing (ε : ℝ) (z w : ℂ) :
    truncKernel ε z w + singKernel ε z w = (z - w)⁻¹ := by
  unfold truncKernel singKernel; ring

theorem measurable_singKernel (ε : ℝ) :
    Measurable (Function.uncurry (singKernel ε)) := by
  have : Measurable fun p : ℂ × ℂ => cutoff (‖p.1 - p.2‖ / ε) :=
    (cutoff_continuous.measurable).comp (by fun_prop)
  unfold singKernel Function.uncurry
  fun_prop

theorem measurable_truncKernel (ε : ℝ) :
    Measurable (Function.uncurry (truncKernel ε)) := by
  have : Measurable fun p : ℂ × ℂ => cutoff (‖p.1 - p.2‖ / ε) :=
    (cutoff_continuous.measurable).comp (by fun_prop)
  unfold truncKernel Function.uncurry
  fun_prop

theorem norm_singKernel_le {ε : ℝ} (hε : 0 < ε) (z w : ℂ) :
    ‖singKernel ε z w‖ ^ (3 / 2 : ℝ) ≤ singProfile ε ‖z - w‖ := by
  have hn := singProfile_nonneg ε (norm_nonneg (z - w))
  by_cases h : ‖z - w‖ ≤ ε
  · have e : singProfile ε ‖z - w‖ = ‖z - w‖ ^ (-(3 / 2 : ℝ)) := by
      unfold singProfile; rw [indicator_of_mem (show _ ∈ Iic ε from h)]
    rw [e]
    have h1 : ‖singKernel ε z w‖ ≤ ‖z - w‖⁻¹ := by
      unfold singKernel
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (cutoff_nonneg _)]
      calc cutoff (‖z - w‖ / ε) * ‖z - w‖⁻¹ ≤ 1 * ‖z - w‖⁻¹ := by
            gcongr; exact cutoff_le_one _
        _ = _ := one_mul _
    calc ‖singKernel ε z w‖ ^ (3 / 2 : ℝ) ≤ (‖z - w‖⁻¹) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
      _ = _ := by rw [Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
  · have h' := not_le.1 h
    have : cutoff (‖z - w‖ / ε) = 0 := by
      refine cutoff_of_ge ?_
      rw [le_div_iff₀ hε]; linarith
    have e : singKernel ε z w = 0 := by unfold singKernel; rw [this]; simp
    rw [e, norm_zero, Real.zero_rpow (by norm_num)]
    exact hn

theorem lintegral_sing_column_le {ε : ℝ} (hε : 0 < ε) (s : Set ℂ) (w : ℂ) :
    ∫⁻ z in s, ‖singKernel ε z w‖ₑ ^ (3 / 2 : ℝ) ≤ ENNReal.ofReal (4 * Real.pi * ε ^ (1 / 2 : ℝ)) := by
  calc ∫⁻ z in s, ‖singKernel ε z w‖ₑ ^ (3 / 2 : ℝ)
      ≤ ∫⁻ z in s, ENNReal.ofReal (singProfile ε ‖z - w‖) := by
        refine lintegral_mono (fun z => ?_)
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (norm_singKernel_le hε z w)
    _ ≤ ∫⁻ z, ENNReal.ofReal (singProfile ε ‖z - w‖) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ z, singProfile ε ‖z - w‖) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_singProfile ε w)
          (Filter.Eventually.of_forall (fun z => singProfile_nonneg _ (norm_nonneg _)))).symm
    _ = _ := by rw [integral_singProfile hε]

theorem norm_truncKernel_le {ε : ℝ} (hε : 0 < ε) (z w : ℂ) :
    ‖truncKernel ε z w‖ ≤ 2 / ε := by
  unfold truncKernel
  by_cases h : ‖z - w‖ ≤ ε / 2
  · have : cutoff (‖z - w‖ / ε) = 1 := by
      refine cutoff_of_le ?_
      rw [div_le_iff₀ hε]; linarith
    rw [this]; simp; positivity
  · have h' := not_le.1 h
    rw [norm_mul, norm_inv]
    have h1 : ‖(1 : ℂ) - (cutoff (‖z - w‖ / ε) : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [cutoff_le_one (‖z - w‖ / ε)])]
      linarith [cutoff_nonneg (‖z - w‖ / ε)]
    have h2 : ‖z - w‖⁻¹ ≤ 2 / ε := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hε]; linarith
    calc ‖(1 : ℂ) - (cutoff (‖z - w‖ / ε) : ℂ)‖ * ‖z - w‖⁻¹ ≤ 1 * (2 / ε) := by
          gcongr
      _ = 2 / ε := one_mul _

/-- **Truncation estimate.** For integrable `f`, `‖L f - L_ε f‖_{L^{3/2}(s)} ≤ A₃ ε^{1/3} ‖f‖₁`
with `A₃ = (4π)^{2/3}`; valid for every `ε > 0` and every set `s`. -/
theorem eLpNorm_cauchyOp_sub_truncOp_le {ε : ℝ} (hε : 0 < ε) (s : Set ℂ) {f : ℂ → ℂ}
    (hf : Integrable f volume) :
    eLpNorm (fun z => cauchyOp f z - truncOp ε f z) (3 / 2) (volume.restrict s) ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ)) * ∫⁻ w, ‖f w‖ₑ := by
  have hA := lintegral_sing_column_le hε s
  have hint : ∀ᵐ z ∂(volume.restrict s), Integrable (fun w => singKernel ε z w * f w) volume :=
    ae_integrable_kernel (singKernel ε) (measurable_singKernel ε) hf ENNReal.ofReal_ne_top hA
  have hint2 : ∀ z, Integrable (fun w => truncKernel ε z w * f w) volume := by
    intro z
    refine hf.bdd_mul (c := 2 / ε) ?_ (Filter.Eventually.of_forall (fun w => ?_))
    · exact ((measurable_truncKernel ε).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact norm_truncKernel_le hε z w
  have hae : (fun z => cauchyOp f z - truncOp ε f z) =ᵐ[volume.restrict s]
      (fun z => ∫ w, singKernel ε z w * f w) := by
    filter_upwards [hint] with z hz
    have : (fun w => (z - w)⁻¹ * f w) =
        fun w => truncKernel ε z w * f w + singKernel ε z w * f w := by
      funext w; rw [← add_mul, trunc_add_sing]
    unfold cauchyOp truncOp
    rw [this, integral_add (hint2 z) hz]; ring
  rw [eLpNorm_congr_ae hae]
  refine (eLpNorm_kernel_le (singKernel ε) (measurable_singKernel ε) hf.aestronglyMeasurable hA).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hε.le]
  norm_num

end PLaplaceGenus

#print axioms PLaplaceGenus.eLpNorm_cauchyOp_sub_truncOp_le
