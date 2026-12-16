module

public import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

public section

open Filter Set Function Metric
open scoped Topology InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial power map used in the natural Sobolev gradient of the p-energy. -/
def radialGradientPower (a : ℝ) (x : E) : E := ‖x‖ ^ a • x

theorem hasFDerivAt_radialGradientPower_ne_zero {a : ℝ} {x : E} (hx : x ≠ 0) :
    HasFDerivAt (radialGradientPower a)
      (‖x‖ ^ a • ContinuousLinearMap.id ℝ E +
        ((a * ‖x‖ ^ (a - 2)) • innerSL ℝ x).smulRight x) x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hSq := hasFDerivAt_norm_rpow x (by norm_num : (1 : ℝ) < 2)
  have hPow := hSq.rpow_const (p := a / 2)
    (Or.inl ((Real.rpow_ne_zero hn.le (by norm_num : (2 : ℝ) ≠ 0)).2 hn.ne'))
  have hident : (fun w : E => (‖w‖ ^ (2 : ℝ)) ^ (a / 2)) = fun w => ‖w‖ ^ a := by
    ext w
    rw [← Real.rpow_mul (norm_nonneg w), show (2 : ℝ) * (a / 2) = a by ring]
  rw [hident] at hPow
  have hCoeff : (a / 2) * (‖x‖ ^ (2 : ℝ)) ^ (a / 2 - 1) * (2 * ‖x‖ ^ ((2 : ℝ) - 2)) =
      a * ‖x‖ ^ (a - 2) := by
    rw [← Real.rpow_mul (norm_nonneg x), show (2 : ℝ) * (a / 2 - 1) = a - 2 by ring]
    norm_num
    ring
  rw [smul_smul, hCoeff] at hPow
  exact hPow.smul (hasFDerivAt_id x)

theorem hasFDerivAt_radialGradientPower_zero {a : ℝ} (ha : 0 < a) :
    HasFDerivAt (radialGradientPower a : E → E) (0 : E →L[ℝ] E) (0 : E) := by
  rw [hasFDerivAt_iff_tendsto]
  have h0 : Tendsto (fun x : E => ‖x‖ ^ a) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, norm_zero, Real.zero_rpow ha.ne'] using
      ((continuousAt_id (x := (0 : E))).norm.rpow_const (Or.inr ha.le)).tendsto
  refine h0.congr' (Eventually.of_forall fun x => ?_)
  by_cases h : x = 0
  · simp [h, radialGradientPower, Real.zero_rpow ha.ne']
  · simp only [radialGradientPower, smul_zero, zero_apply, sub_zero, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [← mul_assoc, mul_comm ‖x‖⁻¹, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), mul_one]

private theorem radialGradientPower_zero_exp : (radialGradientPower 0 : E → E) = id :=
  funext fun z => by simp [radialGradientPower]

theorem norm_fderiv_radialGradientPower_le {a : ℝ} (ha : 0 ≤ a) (x : E) :
    ‖fderiv ℝ (radialGradientPower a) x‖ ≤ (1 + a) * ‖x‖ ^ a := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa only [radialGradientPower_zero_exp, fderiv_id, Real.rpow_zero, add_zero, mul_one] using
      (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1)
  by_cases hx : x = 0
  · subst x
    rw [(hasFDerivAt_radialGradientPower_zero ha).fderiv, norm_zero]
    positivity
  rw [(hasFDerivAt_radialGradientPower_ne_zero hx).fderiv]
  have hn := norm_pos_iff.mpr hx
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hCoeff : 0 ≤ a * ‖x‖ ^ (a - 2) := by positivity
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul]
  calc
    _ ≤ ‖‖x‖ ^ a • v‖ + ‖(a * ‖x‖ ^ (a - 2) * ⟪x, v⟫_ℝ) • x‖ := norm_add_le _ _
    _ = ‖x‖ ^ a * ‖v‖ + (a * ‖x‖ ^ (a - 2)) * |⟪x, v⟫_ℝ| * ‖x‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hCoeff,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    _ ≤ ‖x‖ ^ a * ‖v‖ + (a * ‖x‖ ^ (a - 2)) * (‖x‖ * ‖v‖) * ‖x‖ := by
      gcongr
      exact abs_real_inner_le_norm _ _
    _ = (1 + a) * ‖x‖ ^ a * ‖v‖ := by
      have h : ‖x‖ ^ (a - 2) * ‖x‖ * ‖x‖ = ‖x‖ ^ a := by
        rw [mul_assoc, ← pow_two, ← Real.rpow_natCast, ← Real.rpow_add hn]
        norm_num
      linear_combination a * ‖v‖ * h

/-- The difference of the natural gradient is controlled by the
standard nonlinear weight times the difference of the raw gradients. -/
theorem norm_radialGradientPower_sub_le {a : ℝ} (ha : 0 ≤ a) (x y : E) :
    ‖radialGradientPower a y - radialGradientPower a x‖ ≤
      (1 + a) * (‖x‖ + ‖y‖) ^ a * ‖y - x‖ := by
  have hDiff (z : E) : DifferentiableAt ℝ (radialGradientPower a) z := by
    rcases ha.eq_or_lt with rfl | aPos
    · simpa only [radialGradientPower_zero_exp] using differentiableAt_id (𝕜 := ℝ) (x := z)
    · by_cases hz : z = 0
      · subst z
        exact (hasFDerivAt_radialGradientPower_zero aPos).differentiableAt
      · exact (hasFDerivAt_radialGradientPower_ne_zero hz).differentiableAt
  let B := closedBall (0 : E) (‖x‖ + ‖y‖)
  have hNorm (z : E) (hz : z ∈ B) : ‖fderiv ℝ (radialGradientPower a) z‖ ≤
      (1 + a) * (‖x‖ + ‖y‖) ^ a := by
    refine (norm_fderiv_radialGradientPower_le ha z).trans ?_
    gcongr
    exact (by simpa only [B, mem_closedBall, dist_zero_right] using hz)
  exact (convex_closedBall (0 : E) (‖x‖ + ‖y‖)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hDiff z) hNorm
    (mem_closedBall.2 (by rw [dist_zero_right]; linarith [norm_nonneg y]))
    (mem_closedBall.2 (by rw [dist_zero_right]; linarith [norm_nonneg x]))

theorem inner_radialGradientPower_sub_ge {a : ℝ} (ha : 0 ≤ a) (x y : E) :
    (2 * (2 : ℝ) ^ a)⁻¹ * (‖x‖ + ‖y‖) ^ a * ‖y - x‖ ^ 2 ≤
      ⟪radialGradientPower a y - radialGradientPower a x, y - x⟫_ℝ := by
  have hSize : (‖x‖ + ‖y‖) ^ a ≤ (2 : ℝ) ^ a * (‖x‖ ^ a + ‖y‖ ^ a) := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · calc
        _ ≤ (2 * ‖y‖) ^ a := Real.rpow_le_rpow (by positivity) (by linarith) ha
        _ = (2 : ℝ) ^ a * ‖y‖ ^ a := Real.mul_rpow (by norm_num) (norm_nonneg _)
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
    · calc
        _ ≤ (2 * ‖x‖) ^ a := Real.rpow_le_rpow (by positivity) (by linarith) ha
        _ = (2 : ℝ) ^ a * ‖x‖ ^ a := Real.mul_rpow (by norm_num) (norm_nonneg _)
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  have hOrder : 0 ≤ (‖y‖ ^ a - ‖x‖ ^ a) * (‖y‖ ^ 2 - ‖x‖ ^ 2) := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg _) h ha))
        (sub_nonneg.mpr (by gcongr))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg _) h ha))
        (sub_nonpos.mpr (by gcongr))
  have hscale : (2 * (2 : ℝ) ^ a)⁻¹ * (‖x‖ + ‖y‖) ^ a ≤
      (‖x‖ ^ a + ‖y‖ ^ a) / 2 := by
    rw [inv_mul_le_iff₀ (by positivity : 0 < 2 * (2 : ℝ) ^ a)]
    convert hSize using 1
    ring
  calc
    _ ≤ (‖x‖ ^ a + ‖y‖ ^ a) / 2 * ‖y - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
    _ ≤ (‖x‖ ^ a + ‖y‖ ^ a) / 2 * ‖y - x‖ ^ 2 +
        (‖y‖ ^ a - ‖x‖ ^ a) * (‖y‖ ^ 2 - ‖x‖ ^ 2) / 2 :=
      le_add_of_nonneg_right (div_nonneg hOrder (by norm_num))
    _ = _ := by
      simp only [radialGradientPower, inner_sub_left, real_inner_smul_left, inner_sub_right,
        real_inner_self_eq_norm_sq, norm_sub_sq_real y x, real_inner_comm x y]
      ring

theorem norm_radialGradientPower {a : ℝ} {x : E} (hx : x ≠ 0) :
    ‖radialGradientPower a x‖ = ‖x‖ ^ (a + 1) := by
  rw [radialGradientPower, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.rpow_add (norm_pos_iff.mpr hx), Real.rpow_one]

theorem norm_radialGradientPower_of_neg_one_lt {a : ℝ} (ha : -1 < a) (x : E) :
    ‖radialGradientPower a x‖ = ‖x‖ ^ (a + 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h : 0 < a + 1 := by linarith
    simp [radialGradientPower, Real.zero_rpow h.ne']
  · exact norm_radialGradientPower hx

theorem continuous_radialGradientPower {a : ℝ} (ha : -1 < a) :
    Continuous (radialGradientPower a : E → E) := by
  apply continuous_iff_continuousAt.2
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have h : 0 < a + 1 := by linarith
    have hlim : Tendsto (fun z : E => ‖z‖ ^ (a + 1)) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq, norm_zero, Real.zero_rpow h.ne'] using
        ((continuousAt_id (x := (0 : E))).norm.rpow_const (Or.inr h.le)).tendsto
    have h0 : radialGradientPower a (0 : E) = 0 := smul_zero _
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_radialGradientPower_of_neg_one_lt ha] using hlim
  · exact (hasFDerivAt_radialGradientPower_ne_zero hx).continuousAt

/-- Radial power maps with exponent above minus one have an explicit
inverse, including at the zero vector. -/
theorem radialGradientPower_inverse {a : ℝ} (ha : -1 < a) (x : E) :
    radialGradientPower ((a + 1)⁻¹ - 1) (radialGradientPower a x) = x := by
  by_cases hx : x = 0
  · simp only [hx, radialGradientPower, smul_zero]
  have ha' : 0 < a + 1 := by linarith
  rw [show radialGradientPower ((a + 1)⁻¹ - 1) (radialGradientPower a x) =
    ‖radialGradientPower a x‖ ^ ((a + 1)⁻¹ - 1) • radialGradientPower a x from rfl,
    norm_radialGradientPower hx]
  conv_lhs => enter [2]; rw [radialGradientPower]
  rw [← Real.rpow_mul (norm_nonneg x), smul_smul, ← Real.rpow_add (norm_pos_iff.mpr hx)]
  have he : (a + 1) * ((a + 1)⁻¹ - 1) + a = 0 := by
    field_simp
    ring
  rw [he, Real.rpow_zero, one_smul]

end PLaplaceGenus

#print axioms PLaplaceGenus.norm_radialGradientPower_sub_le
#print axioms PLaplaceGenus.inner_radialGradientPower_sub_ge
#print axioms PLaplaceGenus.radialGradientPower_inverse
#print axioms PLaplaceGenus.continuous_radialGradientPower
