import NaturalGradientPower

open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

/-- The inverse natural-gradient substitution transfers square convergence of
natural values to p-power convergence of ordinary gradient values. -/
theorem norm_sub_rpow_le_sq_naturalGradient_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 2 ≤ p) (x y : E) :
    ‖y - x‖ ^ p ≤ (2 * (2 : ℝ) ^ ((p - 2) / 2)) ^ 2 *
      ‖radialGradientPower ((p - 2) / 2) y - radialGradientPower ((p - 2) / 2) x‖ ^ 2 := by
  let s := (p - 2) / 2
  have hs : 0 ≤ s := by dsimp [s]; linarith
  let d := ‖y - x‖
  let R := ‖radialGradientPower s y - radialGradientPower s x‖
  let C := 2 * (2 : ℝ) ^ s
  have hC : 0 < C := by dsimp [C]; positivity
  by_cases hd : d = 0
  · change d ^ p ≤ C ^ 2 * R ^ 2
    rw [hd, Real.zero_rpow (by linarith : p ≠ 0)]
    positivity
  have hd₀ : 0 < d := lt_of_le_of_ne (norm_nonneg _) (fun h => hd h.symm)
  have hsize : d ^ s ≤ (‖x‖ + ‖y‖) ^ s :=
    Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le y x).trans_eq (add_comm _ _)) hs
  have h := (inner_radialGradientPower_sub_ge hs x y).trans
    (real_inner_le_norm (radialGradientPower s y - radialGradientPower s x) (y - x))
  change C⁻¹ * (‖x‖ + ‖y‖) ^ s * d ^ 2 ≤ R * d at h
  have h' : C⁻¹ * d ^ s * d ^ 2 ≤ R * d :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize (inv_nonneg.mpr hC.le)) (sq_nonneg _)).trans h
  have hpow : d ^ (s + 1) ≤ C * R := by
    have h'' : (C⁻¹ * d ^ (s + 1)) * d ≤ R * d := by
      rw [Real.rpow_add hd₀, Real.rpow_one]
      convert h' using 1
      ring
    have h''' := (mul_le_mul_iff_right₀ hC).2 ((mul_le_mul_iff_left₀ hd₀).1 h'')
    rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at h'''
  change d ^ p ≤ C ^ 2 * R ^ 2
  calc
    _ = (d ^ (s + 1)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd₀.le]
      congr 1
      dsimp [s]
      ring
    _ ≤ (C * R) ^ 2 := (sq_le_sq₀ (Real.rpow_nonneg hd₀.le _) (by positivity)).2 hpow
    _ = _ := by ring

end PLaplaceGenus

#print axioms PLaplaceGenus.norm_sub_rpow_le_sq_naturalGradient_sub
