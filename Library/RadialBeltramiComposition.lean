import NaturalGradientPower
import WirtingerInverse
import BeltramiDistortion


open Complex TauCeti
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-- Holomorphic coefficient of the derivative of the radial
gradient transform. -/
def radialWirtingerZ (s : ℝ) (z : ℂ) : ℂ := ((1 + s / 2) * ‖z‖ ^ s : ℝ)

/-- Antiholomorphic coefficient of the derivative of the radial
gradient transform. -/
def radialWirtingerBarZ (s : ℝ) (z : ℂ) : ℂ := ((s / 2) * ‖z‖ ^ (s - 2) : ℝ) * z^2

private theorem ofReal_real_inner_complex (z w : ℂ) :
    (⟪z, w⟫_ℝ : ℂ) = (conj z * w + z * conj w) / 2 := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply']
  apply Complex.ext
  · simp only [RCLike.re_to_complex, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.div_re, Complex.normSq_ofNat]
    norm_num
    ring
  · simp [RCLike.re_to_complex,
      Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

theorem fderiv_radialGradientPower_eq_wirtingerPartsCLM
    (s : ℝ) {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (radialGradientPower s) z = wirtingerPartsCLM (radialWirtingerZ s z) (radialWirtingerBarZ s z) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [(hasFDerivAt_radialGradientPower_ne_zero hz).fderiv]
  ext w : 1
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul, Complex.real_smul, radialWirtingerZ, radialWirtingerBarZ,
    wirtingerPartsCLM_apply, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_ofNat, ofReal_real_inner_complex]
  have hRad : ((‖z‖ ^ (s - 2) : ℝ) : ℂ) * (conj z * z) = (‖z‖ ^ s : ℝ) := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, ← Complex.ofReal_mul,
      ← Real.rpow_natCast, ← Real.rpow_add hn]
    norm_num
  calc
    _ = (‖z‖ ^ s : ℝ) * w + (s : ℂ) / 2 * ((‖z‖ ^ (s - 2) : ℝ) * (conj z * z)) * w +
        (s : ℂ) / 2 * (‖z‖ ^ (s - 2) : ℝ) * z^2 * conj w := by ring
    _ = _ := by rw [hRad]; ring

theorem norm_radialWirtingerZ {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    ‖radialWirtingerZ s z‖ = (1 + s / 2) * ‖z‖ ^ s := by
  rw [radialWirtingerZ, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem norm_radialWirtingerBarZ {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : z ≠ 0) :
    ‖radialWirtingerBarZ s z‖ = (s / 2) * ‖z‖ ^ s := by
  have hzN := norm_pos_iff.mpr hz
  rw [radialWirtingerBarZ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_pow, mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hzN]
  norm_num

private theorem wirtinger_composition_jacobian (P Q a b : ℂ) :
    ‖a * P + conj b * Q‖^2 - ‖b * P + conj a * Q‖^2 =
      (‖P‖^2 - ‖Q‖^2) * (‖a‖^2 - ‖b‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem wirtinger_composition_energy_bound (P Q a b : ℂ) :
    ‖a * P + conj b * Q‖^2 + ‖b * P + conj a * Q‖^2 ≤
      2 * (‖P‖ + ‖Q‖)^2 * (‖a‖^2 + ‖b‖^2) := by
  have h₁ : ‖a * P + conj b * Q‖ ≤ ‖a‖ * ‖P‖ + ‖b‖ * ‖Q‖ := by
    simpa only [norm_mul, Complex.norm_conj] using norm_add_le (a * P) (conj b * Q)
  have h₂ : ‖b * P + conj a * Q‖ ≤ ‖b‖ * ‖P‖ + ‖a‖ * ‖Q‖ := by
    simpa only [norm_mul, Complex.norm_conj] using norm_add_le (b * P) (conj a * Q)
  have hsq₁ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have hsq₂ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  have hcross₁ := sq_nonneg (‖a‖ * ‖P‖ - ‖b‖ * ‖Q‖)
  have hcross₂ := sq_nonneg (‖b‖ * ‖P‖ - ‖a‖ * ‖Q‖)
  have hprod : 0 ≤ 4 * ‖P‖ * ‖Q‖ * (‖a‖^2 + ‖b‖^2) := by positivity
  linarith only [hsq₁, hsq₂, hcross₁, hcross₂, hprod]

set_option maxHeartbeats 5000000 in
/-- The generalized elliptic inequality passes to the natural
gradient under radial postcomposition. The zeroth-order term
scales exactly with the new value, and the new ellipticity bound
is uniform all the way to the nonzero values approaching zero. -/
theorem exists_radial_wirtinger_ellipticity_constants {s k d : ℝ}
    (hs : 0 ≤ s) (hk : 0 ≤ k) (hk₁ : k < 1) (hd : 0 ≤ d) :
    ∃ κ D : ℝ, 0 ≤ κ ∧ κ < 1 ∧ 0 ≤ D ∧ ∀ z a b : ℂ, z ≠ 0 →
      ‖b‖ ≤ k * ‖a‖ + d * ‖z‖ →
      let P := radialWirtingerZ s z
      let Q := radialWirtingerBarZ s z
      ‖b * P + conj a * Q‖ ≤ κ * ‖a * P + conj b * Q‖ +
        D * ‖radialGradientPower s z‖ := by
  obtain ⟨C, B, hC, hB, hI⟩ := exists_beltrami_distortion_constants hk hk₁ hd
  have hC' : 1 ≤ C := by
    simpa only [one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, sub_zero,
      mul_one, mul_zero] using hI 1 0 0 zero_le_one le_rfl le_rfl (by simpa using hk)
  let L := 2 * (1 + s) * C
  let H := 2 * (1 + s)^2 * B
  have hL : 1 ≤ L := by dsimp [L]; nlinarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let α := (L - 1) / (L + 1)
  let β := H / (L + 1)
  have hLp : 0 < L + 1 := by linarith
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hL) hLp.le
  have hα₁ : α < 1 := (div_lt_one hLp).2 (by linarith)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  refine ⟨Real.sqrt α, Real.sqrt β, Real.sqrt_nonneg _,
    (Real.sqrt_lt' zero_lt_one).2 (by simpa using hα₁), Real.sqrt_nonneg _, ?_⟩
  intro z a b hz hIab P Q
  let r := ‖z‖ ^ s
  let X := ‖a * P + conj b * Q‖
  let Y := ‖b * P + conj a * Q‖
  let R := ‖radialGradientPower s z‖
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hP : ‖P‖ = (1 + s / 2) * r := norm_radialWirtingerZ hs z
  have hQ : ‖Q‖ = (s / 2) * r := norm_radialWirtingerBarZ hs hz
  have hJac : X^2 - Y^2 = (1 + s) * r^2 * (‖a‖^2 - ‖b‖^2) := by
    rw [show X^2 - Y^2 = _ from wirtinger_composition_jacobian P Q a b, hP, hQ]
    ring
  have hSum : X^2 + Y^2 ≤ 2 * (1 + s)^2 * r^2 * (‖a‖^2 + ‖b‖^2) := by
    refine (wirtinger_composition_energy_bound P Q a b).trans_eq ?_
    rw [hP, hQ]
    ring
  have hR : R = r * ‖z‖ := by
    rw [show R = _ from norm_radialGradientPower (a := s) hz,
      Real.rpow_add (norm_pos_iff.mpr hz), Real.rpow_one]
  have hAB := hI ‖a‖ ‖b‖ ‖z‖ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hIab
  have hBoth : X^2 + Y^2 ≤ L * (X^2 - Y^2) + H * R^2 := by
    refine hSum.trans ((mul_le_mul_of_nonneg_left hAB (by positivity)).trans_eq ?_)
    rw [hJac, hR]
    dsimp [L, H]
    ring
  have hSmall : Y^2 ≤ α * X^2 + β * R^2 := by
    apply (mul_le_mul_iff_right₀ hLp).1
    have hpα : α * (L + 1) = L - 1 := div_mul_cancel₀ _ hLp.ne'
    have hpβ : β * (L + 1) = H := div_mul_cancel₀ _ hLp.ne'
    have hp : (α * X^2 + β * R^2) * (L + 1) = (L - 1) * X^2 + H * R^2 := by
      linear_combination X^2 * hpα + R^2 * hpβ
    rw [mul_comm (L + 1) (α * X^2 + β * R^2), hp]
    linarith only [hBoth]
  have hBound : 0 ≤ Real.sqrt α * X + Real.sqrt β * R := by
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  apply le_of_sq_le_sq _ hBound
  have ht : 0 ≤ 2 * (Real.sqrt α * X) * (Real.sqrt β * R) := by
    dsimp [X, R]
    positivity
  have hw : (Real.sqrt α * X + Real.sqrt β * R)^2 =
      α * X^2 + β * R^2 + 2 * (Real.sqrt α * X) * (Real.sqrt β * R) := by
    rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hα, Real.sq_sqrt hβ]
    ring
  rw [hw]
  exact hSmall.trans (le_add_of_nonneg_right ht)

end PLaplaceGenus

#print axioms PLaplaceGenus.fderiv_radialGradientPower_eq_wirtingerPartsCLM
#print axioms PLaplaceGenus.exists_radial_wirtinger_ellipticity_constants
