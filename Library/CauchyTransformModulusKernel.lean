import CauchyTransformModulusPieces

open MeasureTheory Set Metric

namespace PLaplaceGenus

/-- Pointwise majorant of the kernel difference. -/
private theorem kernel_pointwise {z z' w : ℂ} {h ρ : ℝ} (h0 : 0 < h) (hh : ‖z - z'‖ = h)
    (hw : ‖w - z‖ ≤ ρ) :
    ‖(z - w)⁻¹ - (z' - w)⁻¹‖ ≤
      (Iio (2 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z‖
      + (Iio (3 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z'‖
      + (Icc (2 * h) ρ).indicator (fun r : ℝ => (2 * h) * (r ^ 2)⁻¹) ‖w - z‖ := by
  have hnn1 : 0 ≤ (Iio (3 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z'‖ :=
    indicator_nonneg (fun r _ => inv_nonneg.2 (norm_nonneg _)) _
  have hnn0 : 0 ≤ (Iio (2 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z‖ :=
    indicator_nonneg (fun r _ => inv_nonneg.2 (norm_nonneg _)) _
  have hnn3 : 0 ≤ (Icc (2 * h) ρ).indicator (fun r : ℝ => (2 * h) * (r ^ 2)⁻¹) ‖w - z‖ :=
    indicator_nonneg (fun r _ => by positivity) _
  by_cases hc : ‖w - z‖ < 2 * h
  · have e1 : (Iio (2 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z‖ = ‖z - w‖⁻¹ := by
      rw [indicator_of_mem (show ‖w - z‖ ∈ Iio (2 * h) from hc), norm_sub_rev]
    have hlt : ‖w - z'‖ < 3 * h := by
      calc ‖w - z'‖ = ‖(w - z) + (z - z')‖ := by congr 1; ring
        _ ≤ ‖w - z‖ + ‖z - z'‖ := norm_add_le _ _
        _ < 3 * h := by rw [hh]; linarith
    have e2 : (Iio (3 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z'‖ = ‖z' - w‖⁻¹ := by
      rw [indicator_of_mem (show ‖w - z'‖ ∈ Iio (3 * h) from hlt), norm_sub_rev]
    rw [e1, e2]
    calc ‖(z - w)⁻¹ - (z' - w)⁻¹‖ ≤ ‖(z - w)⁻¹‖ + ‖(z' - w)⁻¹‖ := norm_sub_le _ _
      _ = ‖z - w‖⁻¹ + ‖z' - w‖⁻¹ := by rw [norm_inv, norm_inv]
      _ ≤ _ := by linarith
  · rw [not_lt] at hc
    have e1 : (Iio (2 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z‖ = 0 :=
      indicator_of_notMem (by simpa using hc) _
    have e3 : (Icc (2 * h) ρ).indicator (fun r : ℝ => (2 * h) * (r ^ 2)⁻¹) ‖w - z‖
        = (2 * h) * (‖w - z‖ ^ 2)⁻¹ :=
      indicator_of_mem (show ‖w - z‖ ∈ Icc (2 * h) ρ from ⟨hc, hw⟩) _
    rw [e1, e3]
    set r := ‖w - z‖ with hr
    have hrpos : 0 < r := by linarith
    have hz1 : ‖z - w‖ = r := by rw [norm_sub_rev]
    have hlow : r / 2 ≤ ‖z' - w‖ := by
      have : r - h ≤ ‖z' - w‖ := by
        calc r - h = ‖z - w‖ - ‖z - z'‖ := by rw [hz1, hh]
          _ ≤ ‖(z - w) - (z - z')‖ := norm_sub_norm_le _ _
          _ = ‖z' - w‖ := by congr 1; ring
      linarith
    have hpos : 0 < ‖z' - w‖ := by linarith
    have hzw : z - w ≠ 0 := norm_pos_iff.1 (by rw [hz1]; exact hrpos)
    have hzw' : z' - w ≠ 0 := norm_pos_iff.1 hpos
    have : (z - w)⁻¹ - (z' - w)⁻¹ = ((z' - w) - (z - w)) / ((z - w) * (z' - w)) := by
      field_simp
    rw [this, norm_div, norm_mul, hz1]
    have hnum : ‖(z' - w) - (z - w)‖ = h := by
      rw [← hh, norm_sub_rev]; congr 1; ring
    rw [hnum, div_le_iff₀ (by positivity)]
    have : (2 * h) * (r ^ 2)⁻¹ * (r * ‖z' - w‖) ≥ (2 * h) * (r ^ 2)⁻¹ * (r * (r / 2)) := by
      gcongr
    have h5 := mul_nonneg hnn1 (mul_pos hrpos hpos).le
    have e : (2 * h) * (r ^ 2)⁻¹ * (r * (r / 2)) = h := by field_simp
    nlinarith

/-- **Kernel estimate.** -/
theorem kernel_integral_le {c z z' : ℂ} {R M h : ℝ} (hR : 0 < R) (hz : ‖z - c‖ ≤ M)
    (hh : ‖z - z'‖ = h) (h0 : 0 < h) (h1 : h ≤ 1 / 2) :
    ∫ w in closedBall c R, ‖(z - w)⁻¹ - (z' - w)⁻¹‖ ≤
      (10 * Real.pi * (1 + Real.log (M + R + 1))) * h * (1 + |Real.log h|) := by
  set ρ := M + R + 1 with hρ
  have hM : 0 ≤ M := (norm_nonneg _).trans hz
  have h2ρ : 2 * h ≤ ρ := by rw [hρ]; linarith
  have hρ1 : 1 ≤ ρ := by rw [hρ]; linarith
  obtain ⟨I1, J1⟩ := piece_small_eq (2 * h) (by linarith)
  obtain ⟨I2, J2⟩ := piece_small_eq (3 * h) (by linarith)
  obtain ⟨I3, J3⟩ := piece_large_eq (2 * h) ρ (2 * h) (by linarith) h2ρ
  have K1 := radial_integrable_complex _ z J1
  have K2 := radial_integrable_complex _ z' J2
  have K3 := radial_integrable_complex _ z J3
  have hAB : Integrable (fun w : ℂ => (Iio (2 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z‖
      + (Iio (3 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z'‖) := K1.add K2
  have hG : Integrable (fun w : ℂ => (Iio (2 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z‖
      + (Iio (3 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z'‖
      + (Icc (2 * h) ρ).indicator (fun r : ℝ => (2 * h) * (r ^ 2)⁻¹) ‖w - z‖) := hAB.add K3
  have hGnn : ∀ w : ℂ, 0 ≤ (Iio (2 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z‖
      + (Iio (3 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z'‖
      + (Icc (2 * h) ρ).indicator (fun r : ℝ => (2 * h) * (r ^ 2)⁻¹) ‖w - z‖ := fun w => by
    have a1 : 0 ≤ (Iio (2 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z‖ :=
      indicator_nonneg (fun r _ => inv_nonneg.2 (norm_nonneg _)) _
    have a2 : 0 ≤ (Iio (3 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z'‖ :=
      indicator_nonneg (fun r _ => inv_nonneg.2 (norm_nonneg _)) _
    have a3 : 0 ≤ (Icc (2 * h) ρ).indicator (fun r : ℝ => (2 * h) * (r ^ 2)⁻¹) ‖w - z‖ :=
      indicator_nonneg (fun r _ => by positivity) _
    linarith
  have hmain : ∫ w in closedBall c R, ‖(z - w)⁻¹ - (z' - w)⁻¹‖ ≤
      ∫ w in closedBall c R, ((Iio (2 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z‖
      + (Iio (3 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z'‖
      + (Icc (2 * h) ρ).indicator (fun r : ℝ => (2 * h) * (r ^ 2)⁻¹) ‖w - z‖) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun w => norm_nonneg _) hG.integrableOn ?_
    refine (ae_restrict_iff' measurableSet_closedBall).2 (ae_of_all _ fun w hw => ?_)
    refine kernel_pointwise h0 hh ?_
    have hw' : ‖w - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hw
    calc ‖w - z‖ = ‖(w - c) - (z - c)‖ := by congr 1; ring
      _ ≤ ‖w - c‖ + ‖z - c‖ := norm_sub_le _ _
      _ ≤ ρ := by rw [hρ]; linarith
  have hle := setIntegral_le_integral (μ := volume) (s := closedBall c R) hG (ae_of_all _ hGnn)
  have htot : ∫ w : ℂ, ((Iio (2 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z‖
      + (Iio (3 * h)).indicator (fun r : ℝ => r⁻¹) ‖w - z'‖
      + (Icc (2 * h) ρ).indicator (fun r : ℝ => (2 * h) * (r ^ 2)⁻¹) ‖w - z‖)
      = 2 * Real.pi * (2 * h) + 2 * Real.pi * (3 * h)
        + 2 * Real.pi * ((2 * h) * Real.log (ρ / (2 * h))) := by
    rw [integral_add hAB K3, integral_add K1 K2,
      radial_integral_complex (fun r => (Iio (2 * h)).indicator (fun r : ℝ => r⁻¹) r) z,
      radial_integral_complex (fun r => (Iio (3 * h)).indicator (fun r : ℝ => r⁻¹) r) z',
      radial_integral_complex (fun r => (Icc (2 * h) ρ).indicator
        (fun r : ℝ => (2 * h) * (r ^ 2)⁻¹) r) z, I1, I2, I3]
  have hlog : Real.log (ρ / (2 * h)) ≤ Real.log ρ + |Real.log h| := by
    have hρpos : 0 < ρ := by linarith
    rw [Real.log_div hρpos.ne' (by positivity), Real.log_mul (by norm_num) h0.ne']
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    have := neg_le_abs (Real.log h)
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    linarith
  have hlρ : 0 ≤ Real.log ρ := Real.log_nonneg hρ1
  have hπ := Real.pi_pos
  have hab : 0 ≤ |Real.log h| := abs_nonneg _
  have hp1 : 0 ≤ Real.pi * h := by positivity
  calc _ ≤ _ := hmain.trans hle
    _ = _ := htot
    _ ≤ _ := by
      have e : 2 * Real.pi * (2 * h) + 2 * Real.pi * (3 * h)
        + 2 * Real.pi * ((2 * h) * Real.log (ρ / (2 * h)))
        = 10 * (Real.pi * h) + 4 * (Real.pi * h) * Real.log (ρ / (2 * h)) := by ring
      rw [e]
      have : (4 * (Real.pi * h)) * Real.log (ρ / (2 * h)) ≤
          (4 * (Real.pi * h)) * (Real.log ρ + |Real.log h|) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      nlinarith [mul_nonneg hp1 (mul_nonneg hlρ hab), mul_nonneg hp1 hlρ, mul_nonneg hp1 hab]

end PLaplaceGenus
